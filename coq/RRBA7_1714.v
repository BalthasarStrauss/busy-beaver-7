(* RRBA7_1714.v — 1 machine-checked BB(7) RRBA proofs (shard 1714) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1714_00 : ~halts (TM_from_str "1RB0LA_1LC---_1RG1RD_1RE1LD_0LA1RF_0RB0RE_1LA1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
