(* BSIM7_6674.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134730825856723 ops=22525587 p=12 *)
Lemma bsim_6674_00 : halts (TM_from_str "1RB0LF_1RC0RE_1LC1LD_0LG1LA_1LF0RE_0LB---_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525603). vm_cast_no_check (eq_refl (Some true)). Qed.
