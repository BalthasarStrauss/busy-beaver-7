(* BSIM7_13092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175922086949217 ops=37574280 p=12 *)
Lemma bsim_13092_00 : halts (TM_from_str "1RB---_1RC0LG_1RD0RG_0LE0LE_1LF1LD_1RG0RB_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37574296). vm_cast_no_check (eq_refl (Some true)). Qed.
