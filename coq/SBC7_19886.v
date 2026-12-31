(* SBC7_19886.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19886) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=101 *)
Lemma sbc7_19886_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA0LD_1RE1LB_1RA0LB_1LG1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA0RD_1LE1RB_1LA0RB_1RG1LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19886_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_0LE0RF_0RB0LB_1LG0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_0RE0LF_0LB0RB_1RG0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19886_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_0LE0RF_0RB0LG_1LD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_0RE0LF_0LB0RG_1RD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19886_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1RB_0LE0RF_0RB0LG_1LD0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1LB_0RE0LF_0LB0RG_1RD0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19886_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LA_0RB1LA_1RB---_0LB0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RA_0LB1RA_1LB---_0RB0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19886_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LA_0RB1LE_1RB---_0LB0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RA_0LB1RE_1LB---_0RB0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19886_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LA_1RE1LA_0LA1RG_0LE0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19886_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LF0LD_1RA1LE_0RE0LB_0RD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19886_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LG0LD_0LE0LB_1LF---_1RA0RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RG0RD_0RE0RB_1RF---_1LA0LF_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19886_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB0RD_1RE1LA_0LA1RC_0LE0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19886_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RC1RB_1RE1LF_0LA1RG_0LE1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19886_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF0LD_1RA1LE_0RE0LB_---1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19886_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF0LD_1RA1LE_0RE0LB_---1RG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19886_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_1RD0LG_0RC---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19886_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_1RD0RG_0RC---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
