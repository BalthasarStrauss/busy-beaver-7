(* RRBA7_2266.v — 1 machine-checked BB(7) RRBA proofs (shard 2266) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2266_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LC0LD_1LE1RA_1RG0LF_0LG1LE_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
