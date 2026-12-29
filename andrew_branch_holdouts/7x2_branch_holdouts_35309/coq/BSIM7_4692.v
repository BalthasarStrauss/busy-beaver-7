(* BSIM7_4692.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95919008871 ops=55979772 p=12 *)
Lemma bsim_4692_00 : halts (TM_from_str "1RB1LA_0LA1RC_1RB0LD_1RE1LC_1LF---_1RG1RF_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979788). vm_cast_no_check (eq_refl (Some true)). Qed.
