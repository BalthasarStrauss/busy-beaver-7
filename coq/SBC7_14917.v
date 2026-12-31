(* SBC7_14917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14917_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RF1LD_0RE1RA_0RF0LB_1LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14917_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RF1LD_0RE1RA_0RF0LE_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_14917_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1LE1LD_1RB1RF_1RA0RG_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14917_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1RA0LG_0RE1LA_1RD0LB_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [1;0;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14917_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD1LC_1RD1RA_1RC0RG_---0LB_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14917_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_0RB0LF_1RD0LA_0LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RE0RD_0LB0RF_1LD0RA_0RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14917_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_0RB0LF_1RD0LA_0LE1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RE0RD_0LB0RF_1LD0RA_0RE1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14917_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_0RB0LG_1RD0LA_0LE0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RE0RD_0LB0RG_1LD0RA_0RE0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14917_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LE0LD_0RB0LG_1RD0LA_0LE0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RE0RD_0LB0RG_1LD0RA_0RE0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=101 *)
Lemma sbc7_14917_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF1LD_1RA1LA_---1RA_1RG0LB_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14917_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG1LD_1RA1LA_0RB1RA_1LD0LB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14917_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RA1LD_1LE---_0LC0LG_0LC1LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LA1RD_1RE---_0RC0RG_0RC1RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14917_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RA1LD_1LE---_0LC0LG_1RB1LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LA1RD_1RE---_0RC0RG_1LB1RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14917_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RA1LD_1LE---_0LC0LG_1RB1LF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LA1RD_1RE---_0RC0RG_1LB1RF_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14917_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RA1LD_1LE1RG_0LC0LD_1RB1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LA1RD_1RE1LG_0RC0RD_1LB1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
