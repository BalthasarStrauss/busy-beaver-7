(* SBC7_16775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16775_00 : ~halts (TM_from_str "1RB1RC_1LC0LE_0LF1RD_---0RE_1LC1RA_1RG1LG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16775_01 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RG0LD_0RA1LB_1RD1LF_1LD---_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RE_0LG0RD_0LA1RB_1LD1RF_1RD---_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16775_02 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LF1RD_---1RE_0LF0RA_1LG0RB_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16775_03 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LF1RD_1RG1RE_0LF0RA_0LD0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16775_04 : ~halts (TM_from_str "1RB1RC_1LC0LF_---1LD_1LE1LB_1RA0LG_1RE0RF_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_---1RD_1RE1RB_1LA0RG_1LE0LF_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16775_05 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16775_06 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RD0LC_1LE1RF_1LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_16775_07 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LD0RA_0RC0LE_1LB---_0LG1RA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1RD0LA_0LC0RE_1RB---_0RG1LA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_16775_08 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LD0RA_0RC0LE_1LB---_0LG1RA_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RF_1RD0LA_0LC0RE_1RB---_0RG1LA_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_16775_09 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RA0LD_0RE1LB_0RC0LG_0LG1RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C A [0] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16775_10 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LB0LD_1RE1LF_0RF---_0LA1RA_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RB0RD_1LE1RF_0LF---_0RA1LA_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16775_11 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LB0RD_0LA1LE_0LF---_1RA1LD_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RB0LD_0RA1RE_0RF---_1LA1RD_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16775_12 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LD0LB_1LE0RF_0RA1LB_1RD1LF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RD0RB_1RE0LF_0LA1RB_1LD1RF_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16775_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LE0LD_1LB---_0RF0RA_1RF0RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RE0RD_1RB---_0LF0LA_1LF0LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16775_14 : ~halts (TM_from_str "1RB1RC_1LC0LG_0LE0LD_1LB---_0RF1LE_1RF0RA_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RG_0RE0RD_1RB---_0LF1RE_1LF0LA_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
