(* BSIM7_7434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2372561352888777 ops=313032288 p=12 *)
Lemma bsim_7434_00 : halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_1RB1LE_1LD0LE_1RG0RE_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 313032304). vm_cast_no_check (eq_refl (Some true)). Qed.
