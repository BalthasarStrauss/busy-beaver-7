(* RRBA7_1201.v — 1 machine-checked BB(7) RRBA proofs (shard 1201) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1201_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_0LA1RE_0LF1RB_1RE1LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
