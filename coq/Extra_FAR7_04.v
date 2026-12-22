(* Extra_FAR7_04.v — 50 machine-checked BB(7) NONHALT_FAR proofs (shard 4) *)
From BusyCoq Require Import FAR7_Base.

Local Definition dfa_0 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63)].
Local Definition dfa_1 : ExplicitDFA.config_t := [(0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (128%uint63, 129%uint63); (130%uint63, 131%uint63); (132%uint63, 133%uint63); (134%uint63, 135%uint63); (136%uint63, 137%uint63); (138%uint63, 139%uint63); (140%uint63, 141%uint63); (142%uint63, 143%uint63); (144%uint63, 145%uint63); (146%uint63, 147%uint63); (148%uint63, 149%uint63); (150%uint63, 151%uint63); (152%uint63, 153%uint63); (154%uint63, 155%uint63); (156%uint63, 157%uint63); (158%uint63, 159%uint63); (160%uint63, 161%uint63); (162%uint63, 163%uint63); (164%uint63, 165%uint63); (166%uint63, 167%uint63); (168%uint63, 169%uint63); (170%uint63, 171%uint63); (172%uint63, 173%uint63); (174%uint63, 175%uint63); (176%uint63, 177%uint63); (178%uint63, 179%uint63); (180%uint63, 181%uint63); (182%uint63, 183%uint63); (184%uint63, 185%uint63); (186%uint63, 187%uint63); (188%uint63, 189%uint63); (190%uint63, 191%uint63); (192%uint63, 193%uint63); (194%uint63, 195%uint63); (196%uint63, 197%uint63); (198%uint63, 199%uint63); (200%uint63, 201%uint63); (202%uint63, 203%uint63); (204%uint63, 205%uint63); (206%uint63, 207%uint63); (208%uint63, 209%uint63); (210%uint63, 211%uint63); (212%uint63, 213%uint63); (214%uint63, 215%uint63); (216%uint63, 217%uint63); (218%uint63, 219%uint63); (220%uint63, 221%uint63); (222%uint63, 223%uint63); (224%uint63, 225%uint63); (226%uint63, 227%uint63); (228%uint63, 229%uint63); (230%uint63, 231%uint63); (232%uint63, 233%uint63); (234%uint63, 235%uint63); (236%uint63, 237%uint63); (238%uint63, 239%uint63); (240%uint63, 241%uint63); (242%uint63, 243%uint63); (244%uint63, 245%uint63); (246%uint63, 247%uint63); (248%uint63, 249%uint63); (250%uint63, 251%uint63); (252%uint63, 253%uint63); (254%uint63, 255%uint63); (0%uint63, 1%uint63); (2%uint63, 3%uint63); (4%uint63, 5%uint63); (6%uint63, 7%uint63); (8%uint63, 9%uint63); (10%uint63, 11%uint63); (12%uint63, 13%uint63); (14%uint63, 15%uint63); (16%uint63, 17%uint63); (18%uint63, 19%uint63); (20%uint63, 21%uint63); (22%uint63, 23%uint63); (24%uint63, 25%uint63); (26%uint63, 27%uint63); (28%uint63, 29%uint63); (30%uint63, 31%uint63); (32%uint63, 33%uint63); (34%uint63, 35%uint63); (36%uint63, 37%uint63); (38%uint63, 39%uint63); (40%uint63, 41%uint63); (42%uint63, 43%uint63); (44%uint63, 45%uint63); (46%uint63, 47%uint63); (48%uint63, 49%uint63); (50%uint63, 51%uint63); (52%uint63, 53%uint63); (54%uint63, 55%uint63); (56%uint63, 57%uint63); (58%uint63, 59%uint63); (60%uint63, 61%uint63); (62%uint63, 63%uint63); (64%uint63, 65%uint63); (66%uint63, 67%uint63); (68%uint63, 69%uint63); (70%uint63, 71%uint63); (72%uint63, 73%uint63); (74%uint63, 75%uint63); (76%uint63, 77%uint63); (78%uint63, 79%uint63); (80%uint63, 81%uint63); (82%uint63, 83%uint63); (84%uint63, 85%uint63); (86%uint63, 87%uint63); (88%uint63, 89%uint63); (90%uint63, 91%uint63); (92%uint63, 93%uint63); (94%uint63, 95%uint63); (96%uint63, 97%uint63); (98%uint63, 99%uint63); (100%uint63, 101%uint63); (102%uint63, 103%uint63); (104%uint63, 105%uint63); (106%uint63, 107%uint63); (108%uint63, 109%uint63); (110%uint63, 111%uint63); (112%uint63, 113%uint63); (114%uint63, 115%uint63); (116%uint63, 117%uint63); (118%uint63, 119%uint63); (120%uint63, 121%uint63); (122%uint63, 123%uint63); (124%uint63, 125%uint63); (126%uint63, 127%uint63); (128%uint63, 129%uint63); (130%uint63, 131%uint63); (132%uint63, 133%uint63); (134%uint63, 135%uint63); (136%uint63, 137%uint63); (138%uint63, 139%uint63); (140%uint63, 141%uint63); (142%uint63, 143%uint63); (144%uint63, 145%uint63); (146%uint63, 147%uint63); (148%uint63, 149%uint63); (150%uint63, 151%uint63); (152%uint63, 153%uint63); (154%uint63, 155%uint63); (156%uint63, 157%uint63); (158%uint63, 159%uint63); (160%uint63, 161%uint63); (162%uint63, 163%uint63); (164%uint63, 165%uint63); (166%uint63, 167%uint63); (168%uint63, 169%uint63); (170%uint63, 171%uint63); (172%uint63, 173%uint63); (174%uint63, 175%uint63); (176%uint63, 177%uint63); (178%uint63, 179%uint63); (180%uint63, 181%uint63); (182%uint63, 183%uint63); (184%uint63, 185%uint63); (186%uint63, 187%uint63); (188%uint63, 189%uint63); (190%uint63, 191%uint63); (192%uint63, 193%uint63); (194%uint63, 195%uint63); (196%uint63, 197%uint63); (198%uint63, 199%uint63); (200%uint63, 201%uint63); (202%uint63, 203%uint63); (204%uint63, 205%uint63); (206%uint63, 207%uint63); (208%uint63, 209%uint63); (210%uint63, 211%uint63); (212%uint63, 213%uint63); (214%uint63, 215%uint63); (216%uint63, 217%uint63); (218%uint63, 219%uint63); (220%uint63, 221%uint63); (222%uint63, 223%uint63); (224%uint63, 225%uint63); (226%uint63, 227%uint63); (228%uint63, 229%uint63); (230%uint63, 231%uint63); (232%uint63, 233%uint63); (234%uint63, 235%uint63); (236%uint63, 237%uint63); (238%uint63, 239%uint63); (240%uint63, 241%uint63); (242%uint63, 243%uint63); (244%uint63, 245%uint63); (246%uint63, 247%uint63); (248%uint63, 249%uint63); (250%uint63, 251%uint63); (252%uint63, 253%uint63); (254%uint63, 255%uint63)].

(* ngram_7 mir=True *)
Lemma nonhalt_004_00 : ~halts (TM_from_str "1RB1RG_0LC1RA_1LF1RD_0RE0RD_1RC0LA_0RB0LF_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0RC1LA_1RF1LD_0LE0LD_1LC0RA_0LB0RF_0RA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_01 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1LA_0LE1LC_1LF0LE_1LB0LC_---0RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1RA_0RE1RC_1RF0RE_1RB0RC_---0LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_02 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1LA_0LE1LC_1LF0LE_1LB0LC_---1RA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1RA_0RE1RC_1RF0RE_1RB0RC_---1LA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_03 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RA_0LE0LD_0RF0LC_1LA---_0RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LA_0RE0RD_0LF0RC_1RA---_0LD0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_04 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RA_0LE0LD_0RF0LC_1LA---_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LA_0RE0RD_0LF0RC_1RA---_0LD0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_05 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RA_0LE0LD_0RF0LC_1LA---_0RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LA_0RE0RD_0LF0RC_1RA---_0LD1LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_06 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RA_0LE0LD_1RF0LC_1RA---_0RD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LA_0RE0RD_1LF0RC_1LA---_0LD0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_07 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RA_0LE0LD_1RF0LC_1RA---_0RD0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LA_0RE0RD_1LF0RC_1LA---_0LD0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_08 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RA_0LE0LD_1RF0LC_1RA---_0RD1RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LA_0RE0RD_1LF0RC_1LA---_0LD1LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_09 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RA_0LE0LD_1RF0LC_1RA---_0RD1RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0LA_0RE0RD_1LF0RC_1LA---_0LD1LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE1LD_0RC1RF_0LB0RE_0LA---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE1RD_0LC1LF_0RB0LE_0RA---") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_0LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_0RA0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_0LC0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_0RC0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_0LF0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_0RF0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_0LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_0RG0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_15 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_0RA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_0LA0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_16 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_0RB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_0LB0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_0RE0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_0LE0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_18 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_1LA0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_1RA0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_19 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_1LB0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_1RB0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_1LD0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_1RD0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD1LB_1RE1LD_0RA0RD_---0LC_1LG0RE") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD1RB_1LE1RD_0LA0LD_---0RC_1RG0LE") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_22 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_0RA0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_23 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_0LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_0RC0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_0LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_0RG0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_25 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_0LA0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_26 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_0RB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_0LB0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_27 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_0RD0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_0LD0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_28 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_1LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_1RA0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_29 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_1RB0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_30 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_1LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_1RE0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_31 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LC_---0LC_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RC_---0RC_1RG0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_32 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_0LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_0RA0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_33 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_0LC0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_0RC0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_34 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_0LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_0RG0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_35 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_0RA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_0LA0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_36 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_0RB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_0LB0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_37 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_0RD0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_0LD0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_38 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_1LA0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_1RA0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_39 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_1LB0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_1RB0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_40 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_1LE0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_1RE0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_41 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA0RE_1RD1LE_---0LC_1LG0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1RC1LF_1LD1RB_0LA0LE_1LD1RE_---0RC_1RG0LD") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_42 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0LF_1RF0LE_0LE1LD_---0RG_1RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0RF_1LF0RE_0RE1RD_---0LG_1LA1RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_43 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0RA_1RE0LD_1RF---_0LB0LC_1RA1LA") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD0LA_1LE0RD_1LF---_0RB0RC_1LA1RA") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_7 mir=True *)
Lemma nonhalt_004_44 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_---1LE_1RA0LE_1RE0LC_0LA0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_---1RE_1LA0RE_1LE0RC_0RA0LF") dfa_0 524288%N 16000000%N 4000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_8 mir=True *)
Lemma nonhalt_004_45 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD1RE_1RC1LB_0RG1RF_1LA0LD_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD1LE_1LC1RB_0LG1LF_1RA0RD_---0LF") dfa_1 1048576%N 32000000%N 12000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_8 mir=True *)
Lemma nonhalt_004_46 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1LA_1LE1RF_1LA0LE_0RA0RG_1RE---") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1RA_1RE1LF_1RA0RE_0LA0LG_1LE---") dfa_1 1048576%N 32000000%N 12000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_8 mir=True *)
Lemma nonhalt_004_47 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LC1RD_1RE1LD_1RF0LE_0RA1RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1RB_0LC0RG_1RC1LD_1LE1RD_1LF0RE_0LA1LG_---0LF") dfa_1 1048576%N 32000000%N 12000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_8 mir=True *)
Lemma nonhalt_004_48 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LC1RD_1RE1LD_1RF0LE_0RA1RG_---0RF") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RC1LD_1LE1RD_1LF0RE_0LA1LG_---0LF") dfa_1 1048576%N 32000000%N 12000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.

(* ngram_8 mir=True *)
Lemma nonhalt_004_49 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LC1LD_0RA1RG_1RF1LE_1RD0LF_---0RD") c0.
Proof. apply (prove_far7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RC1RD_0LA1LG_1LF1RE_1LD0RF_---0LD") dfa_1 1048576%N 32000000%N 12000000%N). check_mirror_id7. native_cast_no_check (eq_refl true). Qed.
