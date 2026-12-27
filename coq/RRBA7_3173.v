(* RRBA7_3173.v — 1 machine-checked BB(7) RRBA proofs (shard 3173) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3173_00 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LC0LD_1LE1LF_0RE1LA_1LD0RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
