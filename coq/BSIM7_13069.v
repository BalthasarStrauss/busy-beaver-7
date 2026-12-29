(* BSIM7_13069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29486286217574 ops=34389338 p=12 *)
Lemma bsim_13069_00 : halts (TM_from_str "1RB0LE_0RC0RB_1LD1RB_0LA0LG_1LF---_1LG1LA_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34389354). vm_cast_no_check (eq_refl (Some true)). Qed.
