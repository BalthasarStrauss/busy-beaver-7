(* SBC7_12784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_00 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_1LC1RE_0RF0LG_1LA0RG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_01 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LC_0LC0RA_1RG0LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0LD_0RE0LB_0LF0RA_1LG1RB_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0LD_0RE0LB_1LC0RA_1RE0LG_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_04 : ~halts (TM_from_str "1RB---_1LC0RD_0RF1LD_1LE1LC_0LC1RF_1LA0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LF1RD_1RE1RC_0RC1LF_1RA0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0RC_1LE0LA_0LF1RG_1LB1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RA0LC_1RE0RA_0RF1LG_1RB1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12784_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1RB_0LE0LC_0RF0RA_1RG0RD_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RD_0RE1LC_1RF1RG_0RA0RE_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12784_08 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RB_0RE0LB_1RC0RE_1RE1LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E B [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_09 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0RE0RG_0LB1RF_0RB1RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12784_10 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0RB_0RE0LD_1LF1RG_0LC0LA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12784_11 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RF1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12784_12 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0RD_0RE1LE_0LF0RA_0RG1RF_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12784_13 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0RD_1LG1RE_0LF0RA_0LG1LF_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LE0LD_1RG1LE_0RF0LA_0RG1RF_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_12784_14 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1RE0LF_1RB0RA_1LC1RG_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
