(* BSIM7_18355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94411994923560 ops=22247325 p=12 *)
Lemma bsim_18355_00 : halts (TM_from_str "1RB0RE_0RC1RE_1LD1RF_1LA1LF_0RC1LC_1RG0LD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22247341). vm_cast_no_check (eq_refl (Some true)). Qed.
