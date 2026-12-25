(* RRBA7_2290.v — 1 machine-checked BB(7) RRBA proofs (shard 2290) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2290_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RA0RG_1LF---_1RG1LF_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
