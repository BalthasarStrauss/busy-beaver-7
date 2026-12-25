(* BSIM7_1313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14535462725629 ops=22135642 p=9 *)
Lemma bsim_1313_00 : halts (TM_from_str "1RB1RF_1RC0LC_1LD1RE_1LB0LD_0RA1LF_1LG1RG_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135658). vm_cast_no_check (eq_refl (Some true)). Qed.
