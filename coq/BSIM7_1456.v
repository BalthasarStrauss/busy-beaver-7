(* BSIM7_1456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284565293821 ops=23623511 p=6 *)
Lemma bsim_1456_00 : halts (TM_from_str "1RB0RC_0LA0RF_1RD0RG_1LE0RA_0LF0LD_1RA0LD_0RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23623527). vm_cast_no_check (eq_refl (Some true)). Qed.
