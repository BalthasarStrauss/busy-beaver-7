(* SBC7_17445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17445_00 : ~halts (TM_from_str "1RB---_0LC0RA_1LF1LD_0RE0LG_1RF0RF_1LG1RD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1RF1RD_0LE0RG_1LF0LF_1RG1LD_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17445_01 : ~halts (TM_from_str "1RB---_0LC0RC_0LG0RD_1LE0RE_1LF1LA_0LG0LE_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_0RG0LD_1RE0LE_1RF1RA_0RG0RE_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17445_02 : ~halts (TM_from_str "1RB---_0LC0RD_0LF1LA_0RE1LB_1LC1RB_1LG0RB_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RF1RA_0LE1RB_1RC1LB_1RG0LB_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17445_03 : ~halts (TM_from_str "1RB---_0LC1LE_1LD1LB_1RC0LF_0RF0RB_1LA1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RD1RB_1LC0RF_0LF0LB_1RA1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B F [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17445_04 : ~halts (TM_from_str "1RB---_0LC1LE_1LD1RD_0RE1LF_1RC0LD_1RB1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RD1LD_0LE1RF_1LC0RD_1LB1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17445_05 : ~halts (TM_from_str "1RB---_0LC1RB_0RE0RD_1RC0LF_1LF1LA_1LG0LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_0LE0LD_1LC0RF_1RF1RA_1RG0RG_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17445_06 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_1RC0RB_0LG1LF_0LB0RB_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_1LC0LB_0RG1RF_0RB0LB_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17445_07 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0RB_1LD1LE_0LF0LB_0LG0LD_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_0LD0LB_1RD1RE_0RF0RB_0RG0RD_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17445_08 : ~halts (TM_from_str "1RB---_0RC0LA_1LB0RD_1LE1RC_1RF1LG_1LE1RF_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1RB0LD_1RE1LC_1LF1RG_1RE1LF_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17445_09 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE0RA_0LA1LF_1LB0LA_1RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE0LA_0RA1RF_1RB0RA_1LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17445_10 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1LE_0LA1LF_1LB0RD_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1RE_0RA1RF_1RB0LD_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17445_11 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RG_0LE1RA_0LA1LF_1LB0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LG_0RE1LA_0RA1RF_1RB0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17445_12 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RF_0LE0RG_0RA1LC_0LD1LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD0LF_0RE0LG_0LA1RC_0RD1RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=111110 d1=111111 d1a=111 *)
Lemma sbc7_17445_13 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RG_1LE0LA_1LF0LD_1LB1LG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LG_1RE0RA_1RF0RD_1RB1RG_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D D G [0] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17445_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LA1LC_0LG1RE_0RF0LB_1LD0RC_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1RA1RC_0RG1LE_0LF0RB_1RD0LC_0LA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
