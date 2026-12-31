(* BSIM7_18214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14535461965194 ops=22135641 p=9 *)
Lemma bsim_18214_00 : halts (TM_from_str "1RB1RE_1RC0LC_1LD1RG_1RE0LD_0LF---_1RG1LB_0RA1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.
