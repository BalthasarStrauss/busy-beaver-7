(* BSIM7_10863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112588536507284 ops=45642313 p=8 *)
Lemma bsim_10863_00 : halts (TM_from_str "1RB1LF_0LC0RE_---1LD_1LA1RG_1RD1LA_0LA1RE_0RC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45642329). vm_cast_no_check (eq_refl (Some true)). Qed.
