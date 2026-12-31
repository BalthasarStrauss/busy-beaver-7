(* SBC7_16573.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16573) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16573_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_0LE1RE_0RA1LF_---0LA_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16573_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_1LE0RE_1RG1LF_0LA---_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16573_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_1LE1RE_1RG1LF_---0LA_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16573_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RE_1LA1RE_---0RF_1LD0LF_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16573_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RG_0RE0LA_1RF---_1LA0RC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD1LG_0LE0RA_1LF---_1RA0LC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16573_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RG_0RE0RF_0LF---_1LA0LD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16573_06 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0LA_0LE0RA_1LF---_1RD1LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_16573_07 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD1LB_1LE1RB_0RG0LF_---0LA_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD1RB_1RE1LB_0LG0RF_---0RA_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16573_08 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD1LD_0RE0LF_1LF1RA_0RA0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16573_09 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD0RD_0RA1LE_1LF0LD_1LA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD0LD_0LA1RE_1RF0RD_1RA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16573_10 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD0RD_0RA1LE_1LF1RB_1LA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD0LD_0LA1RE_1RF1LB_1RA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_16573_11 : ~halts (TM_from_str "1RB1LG_1RC0RE_0LD1LA_1RF1LB_---1RF_0RB1LC_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0RD1RA_1LF1RB_---1LF_0LB1RC_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_16573_12 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LC0RD_1RB1LE_0LD0LF_0RA0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_16573_13 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LC0RD_1RB1LE_0LD0LF_0RA0LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_16573_14 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LC0RD_1RB1LE_0LD0LF_0RD0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.
