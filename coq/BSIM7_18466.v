(* BSIM7_18466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1410470632651 ops=23372618 p=4 *)
Lemma bsim_18466_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LD0LF_1LA0LA_1RB1RE_1RB1RG_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23372634). vm_cast_no_check (eq_refl (Some true)). Qed.
