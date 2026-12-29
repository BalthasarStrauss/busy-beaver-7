(* BSIM7_13733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43177004121 ops=21076222 p=12 *)
Lemma bsim_13733_00 : halts (TM_from_str "1RB1LB_1LA0LC_1LG0LD_1RD0RE_1LF1RE_0LD1LB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076238). vm_cast_no_check (eq_refl (Some true)). Qed.
