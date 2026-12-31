(* SBC7_13840.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13840) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13840_00 : ~halts (TM_from_str "1RB0LE_0LC1RG_0LF1RD_1RE0LF_1LD0RC_0RA1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13840_01 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE0RD_1RC1RA_1LF0RA_1LA0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13840_02 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA0LD_1LE0RF_1RF0LE_0RB1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13840_03 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA0RD_1LE0RF_1RF0LE_0RB1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13840_04 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA0RD_1RC1LB_1LF---_1RD0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LG_1RA0LD_1LC1RB_1RF---_1LD0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13840_05 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA0RD_1RC1LB_1LF---_1RD0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LG_1RA0LD_1LC1RB_1RF---_1LD0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13840_06 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA1RD_1LE0RF_1RF0LE_0RB1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13840_07 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RB1RD_1RE0LF_1LD0RC_0RA1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13840_08 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0LG_1RE1LF_0RF1LG_1LC0LA_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD0RG_1LE1RF_0LF1RG_1RC0RA_0LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13840_09 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF0LE_1LC1RG_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13840_10 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF0LE_1LC1RG_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13840_11 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF0LE_1LC1RG_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13840_12 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF0RG_1LC1RA_0LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13840_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LC_1LC1RG_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13840_14 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF1LC_1LC1RG_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
