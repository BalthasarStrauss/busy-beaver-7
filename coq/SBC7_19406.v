(* SBC7_19406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19406_00 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_0LB0LG_0RA0LF_0RE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19406_01 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_1RC0LB_1LA0RA_0RG---_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19406_02 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_1RC0LB_1LA0RA_0RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19406_03 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_1RC0LB_1LA0RA_0RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19406_04 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_1RC0LB_1LA0RA_0RG---_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19406_05 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RE1LD_1RC0LB_1LA0RA_0RG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19406_06 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LE0LD_1RE---_0RB1LF_0LG1RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_1RE0RD_1LE---_0LB1RF_0RG1LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19406_07 : ~halts (TM_from_str "1RB1LC_0LC1RG_1LE1RD_0RE0RB_1LF0RC_0LA0LE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1LG_1RE1LD_0LE0LB_1RF0LC_0RA0RE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19406_08 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RE1LD_0LB0LB_1LF0RA_0LB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19406_09 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RE1LD_0LB0LB_1LF0RA_0RC1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19406_10 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RE1LD_1RC0LB_1LF0RA_0RE1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19406_11 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LA_1RE1RF_1LF0RB_1RG1RD_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C D [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19406_12 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LA_1RE1RF_1LF0RB_1RG1RD_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C D [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19406_13 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LB_1LE0LF_0RG1RF_0LA1RE_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0RB_1RE0RF_0LG1LF_0RA1LE_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19406_14 : ~halts (TM_from_str "1RB1LC_0RC---_0LD0LB_1RE0LG_0RF1LC_1LG1RE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_0RD0RB_1LE0RG_0LF1RC_1RG1LE_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
