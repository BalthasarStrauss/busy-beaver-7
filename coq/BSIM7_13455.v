(* BSIM7_13455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=271417505010611 ops=41867974 p=12 *)
Lemma bsim_13455_00 : halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE0LA_1LE1RA_1RG0LD_1LD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41867990). vm_cast_no_check (eq_refl (Some true)). Qed.
