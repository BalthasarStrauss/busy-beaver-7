(* RRBA7_1918.v — 1 machine-checked BB(7) RRBA proofs (shard 1918) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1918_00 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_0LA0RE_---1LA_0RG1RE_1LC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
