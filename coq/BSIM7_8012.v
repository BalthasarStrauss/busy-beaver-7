(* BSIM7_8012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58961540485046 ops=23121288 p=12 *)
Lemma bsim_8012_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_0RA0LC_1LF---_0LG0LF_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23121304). vm_cast_no_check (eq_refl (Some true)). Qed.
