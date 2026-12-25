(* RRBA7_1868.v — 1 machine-checked BB(7) RRBA proofs (shard 1868) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1868_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB---_1LD0LE_1RG1LF_1LE1LB_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
