(* BSIM7_2550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11929923818018 ops=17384111 p=12 *)
Lemma bsim_2550_00 : halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0LD_1RB1RF_0RE1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17384127). vm_cast_no_check (eq_refl (Some true)). Qed.
