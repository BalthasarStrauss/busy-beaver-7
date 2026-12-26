(* BSIM7_1761.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43892954204574 ops=25955401 p=12 *)
Lemma bsim_1761_00 : halts (TM_from_str "1RB1LC_1RC1RE_1LD1RE_---0LE_1LF0RB_1LG1RD_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25955417). vm_cast_no_check (eq_refl (Some true)). Qed.
