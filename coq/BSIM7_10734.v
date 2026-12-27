(* BSIM7_10734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=493519335655649 ops=44992886 p=12 *)
Lemma bsim_10734_00 : halts (TM_from_str "1RB---_0RC0LC_1LD1RE_1LE0LG_1LF0RE_1LG0LA_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44992902). vm_cast_no_check (eq_refl (Some true)). Qed.
