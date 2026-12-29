(* BSIM7_13760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37417798342111 ops=21338680 p=8 *)
Lemma bsim_13760_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_0RC1RG_1LA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21338696). vm_cast_no_check (eq_refl (Some true)). Qed.
