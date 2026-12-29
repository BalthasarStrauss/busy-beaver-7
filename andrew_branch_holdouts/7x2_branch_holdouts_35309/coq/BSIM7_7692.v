(* BSIM7_7692.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8769599511998541 ops=464766705 p=12 *)
Lemma bsim_7692_00 : halts (TM_from_str "1RB1LC_1LA0RE_0LD0LF_1LA0RF_1RB0RE_1LC0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 464766721). vm_cast_no_check (eq_refl (Some true)). Qed.
