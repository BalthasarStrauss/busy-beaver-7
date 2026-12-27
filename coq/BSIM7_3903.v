(* BSIM7_3903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2587726844307 ops=21216989 p=12 *)
Lemma bsim_3903_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_0RE1LC_1RC0LC_0RA0LE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21217005). vm_cast_no_check (eq_refl (Some true)). Qed.
