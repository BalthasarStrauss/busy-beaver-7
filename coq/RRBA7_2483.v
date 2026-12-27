(* RRBA7_2483.v — 1 machine-checked BB(7) RRBA proofs (shard 2483) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2483_00 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0RD_1LA1LE_1LF0RG_1LD1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
