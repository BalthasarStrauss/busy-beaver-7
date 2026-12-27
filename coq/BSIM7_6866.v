(* BSIM7_6866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5597371232025 ops=29247970 p=12 *)
Lemma bsim_6866_00 : halts (TM_from_str "1RB0RG_0LC0RC_1RD0LC_1LE0RA_0LF0LD_1RC0RF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29247986). vm_cast_no_check (eq_refl (Some true)). Qed.
