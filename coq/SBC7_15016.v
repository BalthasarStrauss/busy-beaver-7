(* SBC7_15016.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15016) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_15016_00 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RD0LD_1LB1RE_0RC0RF_1RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15016_01 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RA0LD_1LE1RC_0LB1LG_1RG---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15016_02 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_0LE0LC_1LF0LG_1RA0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_0RE0RC_1RF0RG_1LA0LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_15016_03 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_0RA0LF_1RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_0LA0RF_1LG1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [0;0;1] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15016_04 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_0RA0RA_0RG1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_0LA0LA_0LG1LE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15016_05 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_0RA0RA_1RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_0LA0LA_1LG1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15016_06 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_1LF0RA_0RG1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_1RF0LA_0LG1LE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_15016_07 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LD1LB_1RE1LA_1LF0RA_1RG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RD1RB_1LE1RA_1RF0LA_1LG1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15016_08 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LF0RD_1LB1LE_1LA1RE_0LG1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1RF0LD_1RB1RE_1RA1LE_0RG1LD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15016_09 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RD1LA_1LC0RE_1RF---_1RG1RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_15016_10 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RE0RD_---0RB_1LG0LA_1RC0LE_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1LE0LD_---0LB_1RG0RA_1LC0RE_1RF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15016_11 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RF0LD_1RE1RG_1LB1RA_1RA0RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15016_12 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0LG0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15016_13 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15016_14 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RE1LD_0LE0LC_0RB1RA_0RB1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
