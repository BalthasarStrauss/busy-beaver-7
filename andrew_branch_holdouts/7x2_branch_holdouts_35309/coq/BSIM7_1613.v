(* BSIM7_1613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=515691137716 ops=3563409 p=12 *)
Lemma bsim_1613_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_0LE---_0LF1LD_1RG0RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3563425). vm_cast_no_check (eq_refl (Some true)). Qed.
