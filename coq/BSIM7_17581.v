(* BSIM7_17581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44664366944466 ops=24822889 p=12 *)
Lemma bsim_17581_00 : halts (TM_from_str "1RB1LC_1LA0RE_1LD1LG_1LA1LF_1LB0RB_0LF1RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24822905). vm_cast_no_check (eq_refl (Some true)). Qed.
