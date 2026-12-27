(* BSIM7_8939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106530515577659 ops=41121652 p=12 *)
Lemma bsim_8939_00 : halts (TM_from_str "1RB0RA_1RC1RA_1LD1LA_---0LE_1LG0LF_0LB0RG_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41121668). vm_cast_no_check (eq_refl (Some true)). Qed.
