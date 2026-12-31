(* BSIM7_15721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656114351472 ops=27215463 p=12 *)
Lemma bsim_15721_00 : halts (TM_from_str "1RB0LA_0RC---_1RD0LD_0RE0RF_0LF0RA_1LG0RC_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27215479). vm_cast_no_check (eq_refl (Some true)). Qed.
