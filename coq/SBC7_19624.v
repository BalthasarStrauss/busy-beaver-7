(* SBC7_19624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19624_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_0RD0LE_1LA0RG_1RE0LE_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19624_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_0RD0LE_1LA0RG_1RE0LG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19624_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_0RD0LE_1LA0RG_1RE1LD_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19624_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_0RF0LE_1LA0RG_1RE0LE_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19624_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA---_1RF0LE_1LA0RG_1RE0LG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19624_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA0LA_1RF0LE_1LB0LG_0RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19624_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA0LA_1RF0LE_1LB0LG_1RC0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_19624_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RE_0LE0LA_1LA0LF_1LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA1LE_0RE0RA_1RA0RF_1RG1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19624_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0LE_0LE1LB_1LA1LE_0RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0RE_0RE1RB_1RA1RE_0LG0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E B [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19624_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RA_0LE1LB_1LA1LE_0RG0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LA_0RE1RB_1RA1RE_0LG0RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E B [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19624_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RA_0LE1LB_1LA1LE_0RG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LA_0RE1RB_1RA1RE_0LG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E B [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19624_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RB_1RE0LE_1LA1LF_1RG1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19624_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RD_1LE0RG_0LB0LE_0LG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LD_1RE0LG_0RB0RE_0RG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19624_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RD_1LE0RG_0LB0LE_1LG---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LD_1RE0LG_0RB0RE_1RG---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19624_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_0RD0RD_1LE0RG_1LB0LE_---0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0LD0LD_1RE0LG_1RB0RE_---0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.
