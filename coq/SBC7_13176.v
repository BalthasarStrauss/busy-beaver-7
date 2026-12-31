(* SBC7_13176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13176_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF0RG_1LC1LB_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF0LG_1RC1RB_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13176_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13176_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA1RB_1RF0RG_1LC1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA1LB_1LF0LG_1RC1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13176_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RG0LD_1LA---_1RF0RF_1LC1LG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LG0RD_1RA---_1LF0LF_1RC1RG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13176_04 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RG1LD_0RE---_1LA0LE_1RG1LC_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_0LG1RD_0LE---_1RA0RE_1LG1RC_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13176_05 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LE0LD_0RB---_1RB1LB_1RG0LG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RE0RD_0LB---_1LB1RB_1LG0RG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_13176_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LB---_1LF0RC_1LA1LE_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RB---_1RF0LC_1RA1RE_0LA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13176_07 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LD_1RE---_1LE0LF_0LB1LA_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LD1RD_1LE---_1RE0RF_0RB1RA_0LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_13176_08 : ~halts (TM_from_str "1RB0LB_0LC1LA_1LF1LD_1LE1RG_1LB---_0RD0LG_0RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_1RF1RD_1RE1LG_1RB---_0LD0RG_0LF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13176_09 : ~halts (TM_from_str "1RB0LB_0LC1LC_0LF1LD_0RE---_1LG0RC_1RD1LE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RC_0RF1RD_0LE---_1RG0LC_1LD1RE_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13176_10 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LD0RD_1RE0LF_1LA1RF_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RD0LD_1LE0RF_1RA1LF_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13176_11 : ~halts (TM_from_str "1RB0LB_0LC1LE_0LD0RC_0RE1LG_1RF0LC_1LD1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_0RD0LC_0LE1RG_1LF0RC_1RD1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13176_12 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF1RD_1LE1RC_0LB1RA_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_13176_13 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RE1RD_1RC0RG_1LF1RA_0LA1LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13176_14 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RE1LD_1LE0RG_0RA1LB_---1RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LE1RD_1RE0LG_0LA1RB_---1LD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
