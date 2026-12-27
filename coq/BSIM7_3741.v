(* BSIM7_3741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79622268647 ops=30216423 p=8 *)
Lemma bsim_3741_00 : halts (TM_from_str "1RB1LF_1RC0RA_1LD0RE_1LA1LC_0LB0LE_0LG1LB_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30216439). vm_cast_no_check (eq_refl (Some true)). Qed.
