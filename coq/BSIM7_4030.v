(* BSIM7_4030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16540761686214 ops=22699969 p=12 *)
Lemma bsim_4030_00 : halts (TM_from_str "1RB1RF_1LC0RG_1LE1LD_1LE1LB_1RF1RA_1LD0RE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22699985). vm_cast_no_check (eq_refl (Some true)). Qed.
