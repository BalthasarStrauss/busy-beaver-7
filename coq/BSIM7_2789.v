(* BSIM7_2789.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116759775342712 ops=34982850 p=12 *)
Lemma bsim_2789_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1LG_1LF1LE_0RB0LC_0RE1RB_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34982866). vm_cast_no_check (eq_refl (Some true)). Qed.
