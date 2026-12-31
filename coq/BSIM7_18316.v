(* BSIM7_18316.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16540761686222 ops=22699969 p=12 *)
Lemma bsim_18316_00 : halts (TM_from_str "1RB1RF_1LC1RG_0RC1LD_1LE1LB_1RF1RA_1LD0RE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22699985). vm_cast_no_check (eq_refl (Some true)). Qed.
