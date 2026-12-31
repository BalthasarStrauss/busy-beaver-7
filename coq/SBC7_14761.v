(* SBC7_14761.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14761) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14761_00 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1LD_1LE0LB_1LF0RF_0RA0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE1RD_1RE0RB_1RF0LF_0LA0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14761_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_---0LD_1LE1LA_1RC1LF_0LG0LB_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_---0RD_1RE1RA_1LC1RF_0RG0RB_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14761_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_---1LA_1RE1LE_0RF0RC_1LG0LF_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14761_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_---1RA_1LE1RE_1RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14761_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LG0LD_1LE1LA_1RA0LF_0LC1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0RG0RD_1RE1RA_1LA0RF_0RC1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14761_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LG0LD_1LE1LF_1RA1LC_0LB---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0RG0RD_1RE1RF_1LA1RC_0RB---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14761_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LG0LD_1LE1LF_1RA1LC_0LB---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0RG0RD_1RE1RF_1LA1RC_0RB---_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14761_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA1RA_0LE0LG_1LF0LB_0LC1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA1LA_0RE0RG_1RF0RB_0RC1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14761_08 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA1RA_0LE0LG_1LF0LB_1RB1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA1LA_0RE0RG_1RF0RB_1LB1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14761_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RB1RA_1RE0LB_0LF---_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14761_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RF1LD_0LE---_1RC1LB_1RG0LG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_0LF1RD_0RE---_1LC1RB_1LG0RG_0RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14761_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_0RF0RF_0RG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14761_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_0RF0RF_0RG1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14761_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_0RF0RF_1RG1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14761_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_0RG0RF_---1RA_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
