(* SBC7_14615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14615_00 : ~halts (TM_from_str "1RB0RC_0LC0LB_1LG1LD_1LE---_1LF1RB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RB_1RG1RD_1RE---_1RF1LB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14615_01 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RF1LD_1LE0LG_0LC1RB_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RB_1LF1RD_1RE0RG_0RC1LB_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14615_02 : ~halts (TM_from_str "1RB0RC_0LC0LC_0RD1LC_1LF1RE_1RF0LB_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_14615_03 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LE0RD_0RE---_0LF1RA_1RG1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14615_04 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LF0RD_1RE---_1RF1RA_0LG1RA_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14615_05 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LF0RD_1RE---_1RF1RA_0LG1RA_1RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_14615_06 : ~halts (TM_from_str "1RB0RC_0LC0LC_1LF0RD_1RE1LG_1RF1RA_0LD1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14615_07 : ~halts (TM_from_str "1RB0RC_0LC0LC_1RE1LD_1RA1LG_1LF1LA_---0LA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RC_1LE1RD_1LA1RG_1RF1RA_---0RA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14615_08 : ~halts (TM_from_str "1RB0RC_0LC0LC_1RF0LD_0RE0LE_1LB0RA_1RG---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_14615_09 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LF1RD_1RE0RA_1LD1LB_0LG0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1RF1LD_1LE0LA_1RD1RB_0RG0RF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [1] [0;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14615_10 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RA1LD_0LE1LF_1RC1RC_0LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LA1RD_0RE1RF_1LC1LC_0RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14615_11 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RA1LD_0LE1LF_1RD1RC_0LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LA1RD_0RE1RF_1LD1LC_0RG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14615_12 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RA1LD_1RA1LE_0LF0LA_0LG0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LA1RD_1LA1RE_0RF0RA_0RG0RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14615_13 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RA1LD_1RA1LE_0LF0LA_1LG0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LA1RD_1LA1RE_0RF0RA_1RG0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14615_14 : ~halts (TM_from_str "1RB0RC_0LC0LD_1RA1LD_1RA1LE_0LF0LA_1LG0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RD_1LA1RD_1LA1RE_0RF0RA_1RG0RA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
