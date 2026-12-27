(* RRBA7_2892.v — 1 machine-checked BB(7) RRBA proofs (shard 2892) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2892_00 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1LA_1LC---_1LG1LF_1RG0LE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
