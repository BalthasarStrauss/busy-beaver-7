(* SBC7_20324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_20324_00 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE1RD_0RG0RC_0LA0LG_1RG---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_20324_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LA0LD_1LE1LF_0RE1LC_1LG0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_20324_02 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LA0LD_1LE1LF_1LA0LG_1LG0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_20324_03 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LA0LD_1LE1LF_1LA1LC_1LG0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20324_04 : ~halts (TM_from_str "1RB1RF_1LC1RB_---1LD_0RE1LA_1RA0LF_0LG0LC_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_---1RD_0LE1RA_1LA0RF_0RG0RC_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20324_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD1LD_0RE0LC_1RA0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD1RD_0LE0RC_1LA0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20324_06 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD1LD_1LA1LE_0RA0LC_---1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD1RD_1RA1RE_0LA0RC_---1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20324_07 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LE0RD_0RA0LB_1LD0RD_1RG---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20324_08 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LA1RD_1LF0RE_1LF0RA_0LG---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20324_09 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RA0LD_0RE0LB_1RC0RF_1RG---_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20324_10 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_0RG1RE_1RF0RA_0RC0RE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20324_11 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_1LC1RE_1RF---_0RC0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20324_12 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LB_1RG1RE_1RF0RA_0RC0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110101 d1=100101 d1a=1 *)
Lemma sbc7_20324_13 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LD1LC_1LE1LA_0RA0LG_0LB0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_0RD1RC_1RE1RA_0LA0RG_0RB0LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=110101 d1=100101 d1a=1 *)
Lemma sbc7_20324_14 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LD1LC_1LE1LA_0RA0LG_0LD0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_0RD1RC_1RE1RA_0LA0RG_0RD0LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
