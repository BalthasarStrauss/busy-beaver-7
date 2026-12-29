(* BSIM7_14872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907570716039 ops=23539860 p=4 *)
Lemma bsim_14872_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RG_1RF1LF_1RB0LE_1LF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23539876). vm_cast_no_check (eq_refl (Some true)). Qed.
