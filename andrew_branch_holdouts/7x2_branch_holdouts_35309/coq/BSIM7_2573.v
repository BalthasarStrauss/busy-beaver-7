(* BSIM7_2573.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2573) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7632218613159 ops=17753489 p=12 *)
Lemma bsim_2573_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1RB0RF_1LA0LE_1RG0RE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17753505). vm_cast_no_check (eq_refl (Some true)). Qed.
