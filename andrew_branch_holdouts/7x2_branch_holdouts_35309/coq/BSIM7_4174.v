(* BSIM7_4174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=267079531738618 ops=47709078 p=12 *)
Lemma bsim_4174_00 : halts (TM_from_str "1RB0LA_0LC1RD_1LB1LA_0RE0RF_1LF0RA_1RG---_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47709094). vm_cast_no_check (eq_refl (Some true)). Qed.
