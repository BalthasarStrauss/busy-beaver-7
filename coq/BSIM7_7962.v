(* BSIM7_7962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64238820509156 ops=34907283 p=12 *)
Lemma bsim_7962_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD0RE_0LA0LD_1LA1RF_1LA1RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34907299). vm_cast_no_check (eq_refl (Some true)). Qed.
