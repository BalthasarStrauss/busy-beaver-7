(* BSIM7_10626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583195083294 ops=31111480 p=12 *)
Lemma bsim_10626_00 : halts (TM_from_str "1RB0RE_1LC1RB_1LA1RD_---1LA_0RC1RF_1LG1RA_0LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31111496). vm_cast_no_check (eq_refl (Some true)). Qed.
