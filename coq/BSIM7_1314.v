(* BSIM7_1314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21841791909350 ops=22179909 p=12 *)
Lemma bsim_1314_00 : halts (TM_from_str "1RB1LG_0RC0RE_1LD0RB_0LE0RB_1RF1RC_1LA0LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22179925). vm_cast_no_check (eq_refl (Some true)). Qed.
