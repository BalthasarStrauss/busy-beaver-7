(* BSIM7_14697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41231942949708 ops=24412312 p=12 *)
Lemma bsim_14697_00 : halts (TM_from_str "1RB0LF_1RC0LC_1LD0RA_1RF0LE_---0LC_1LG1RD_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24412328). vm_cast_no_check (eq_refl (Some true)). Qed.
