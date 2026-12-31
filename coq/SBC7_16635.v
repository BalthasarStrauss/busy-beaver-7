(* SBC7_16635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16635_00 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD1RE_0LE0RG_1RF0LB_0LA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16635_01 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16635_02 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16635_03 : ~halts (TM_from_str "1RB1RB_0RC1RE_0LD0RG_1LA1LC_0RF---_1LC1RA_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16635_04 : ~halts (TM_from_str "1RB1RB_0RC1RE_0LD0RG_1RE1LC_0RF---_1LC0LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16635_05 : ~halts (TM_from_str "1RB1RB_0RC1RE_0LD0RG_1RE1LC_0RF---_1LC1LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16635_06 : ~halts (TM_from_str "1RB1RB_0RC1RE_0LD0RG_1RE1LC_0RF---_1LC1RB_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16635_07 : ~halts (TM_from_str "1RB1RB_0RC1RE_0RD0LC_0LE0RG_1LF0LA_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16635_08 : ~halts (TM_from_str "1RB1RB_0RC1RE_0RD0LE_0LE0RG_1LF0LA_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16635_09 : ~halts (TM_from_str "1RB1RB_0RC1RE_0RD0LE_1LB0RG_1LF0LA_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_16635_10 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_0RE---_0LG1LF_1LE0LE_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_0LE---_0RG1RF_1RE0RE_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_16635_11 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_0RE---_0LG1LF_1LE0LF_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_0LE---_0RG1RF_1RE0RF_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_16635_12 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LE---_0LG1LF_1LE0LE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RE---_0RG1RF_1RE0RE_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_16635_13 : ~halts (TM_from_str "1RB1RB_0RC1RE_1RD0RA_1LE---_0LG1LF_1LE0LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1LD0LA_1RE---_0RG1RF_1RE0RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_16635_14 : ~halts (TM_from_str "1RB1RB_0RC1RE_1RD0RA_1LE---_0LG1LF_1LE0LF_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1LD0LA_1RE---_0RG1RF_1RE0RF_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.
