(* RRBA7_3064.v — 1 machine-checked BB(7) RRBA proofs (shard 3064) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3064_00 : ~halts (TM_from_str "1RB1RB_1LC---_0RG1LD_1RE0LC_1RF0LF_1RA1RD_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
