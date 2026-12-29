(* BSIM7_1455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=220599497884 ops=2524259 p=12 *)
Lemma bsim_1455_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0RE0LE_---0LF_1LG1LC_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2524275). vm_cast_no_check (eq_refl (Some true)). Qed.
