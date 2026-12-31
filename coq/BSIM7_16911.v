(* BSIM7_16911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34524478454090 ops=21177298 p=12 *)
Lemma bsim_16911_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA1LF_1RB0RE_0LE0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21177314). vm_cast_no_check (eq_refl (Some true)). Qed.
